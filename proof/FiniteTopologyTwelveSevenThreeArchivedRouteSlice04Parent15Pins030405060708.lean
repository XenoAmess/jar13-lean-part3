module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice04Parent15
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice04Parent15_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice04Parent15 3).all (fun inserted =>
      (parentRouteKeys slice04Parent15 Slice04Routes).contains
        (candidateKey slice04Parent15 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice04Parent15 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice04Parent15_pin03_coverage

theorem slice04Parent15_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice04Parent15 4).all (fun inserted =>
      (parentRouteKeys slice04Parent15 Slice04Routes).contains
        (candidateKey slice04Parent15 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice04Parent15 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice04Parent15_pin04_coverage

theorem slice04Parent15_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice04Parent15 5).all (fun inserted =>
      (parentRouteKeys slice04Parent15 Slice04Routes).contains
        (candidateKey slice04Parent15 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice04Parent15 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice04Parent15_pin05_coverage

theorem slice04Parent15_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice04Parent15 6).all (fun inserted =>
      (parentRouteKeys slice04Parent15 Slice04Routes).contains
        (candidateKey slice04Parent15 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice04Parent15 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice04Parent15_pin06_coverage

theorem slice04Parent15_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice04Parent15 7).all (fun inserted =>
      (parentRouteKeys slice04Parent15 Slice04Routes).contains
        (candidateKey slice04Parent15 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice04Parent15 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice04Parent15_pin07_coverage

theorem slice04Parent15_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice04Parent15 8).all (fun inserted =>
      (parentRouteKeys slice04Parent15 Slice04Routes).contains
        (candidateKey slice04Parent15 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice04Parent15 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice04Parent15_pin08_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
