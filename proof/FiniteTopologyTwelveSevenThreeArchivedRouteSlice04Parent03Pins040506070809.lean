module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice04Parent03
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice04Parent03_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice04Parent03 4).all (fun inserted =>
      (parentRouteKeys slice04Parent03 Slice04Routes).contains
        (candidateKey slice04Parent03 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice04Parent03 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice04Parent03_pin04_coverage

theorem slice04Parent03_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice04Parent03 5).all (fun inserted =>
      (parentRouteKeys slice04Parent03 Slice04Routes).contains
        (candidateKey slice04Parent03 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice04Parent03 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice04Parent03_pin05_coverage

theorem slice04Parent03_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice04Parent03 6).all (fun inserted =>
      (parentRouteKeys slice04Parent03 Slice04Routes).contains
        (candidateKey slice04Parent03 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice04Parent03 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice04Parent03_pin06_coverage

theorem slice04Parent03_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice04Parent03 7).all (fun inserted =>
      (parentRouteKeys slice04Parent03 Slice04Routes).contains
        (candidateKey slice04Parent03 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice04Parent03 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice04Parent03_pin07_coverage

theorem slice04Parent03_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice04Parent03 8).all (fun inserted =>
      (parentRouteKeys slice04Parent03 Slice04Routes).contains
        (candidateKey slice04Parent03 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice04Parent03 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice04Parent03_pin08_coverage

theorem slice04Parent03_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice04Parent03 9).all (fun inserted =>
      (parentRouteKeys slice04Parent03 Slice04Routes).contains
        (candidateKey slice04Parent03 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice04Parent03 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice04Parent03_pin09_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
