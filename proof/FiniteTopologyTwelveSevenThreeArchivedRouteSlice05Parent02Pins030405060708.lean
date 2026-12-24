module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice05Parent02
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice05Parent02_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice05Parent02 3).all (fun inserted =>
      (parentRouteKeys slice05Parent02 Slice05Routes).contains
        (candidateKey slice05Parent02 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice05Parent02 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice05Parent02_pin03_coverage

theorem slice05Parent02_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice05Parent02 4).all (fun inserted =>
      (parentRouteKeys slice05Parent02 Slice05Routes).contains
        (candidateKey slice05Parent02 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice05Parent02 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice05Parent02_pin04_coverage

theorem slice05Parent02_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice05Parent02 5).all (fun inserted =>
      (parentRouteKeys slice05Parent02 Slice05Routes).contains
        (candidateKey slice05Parent02 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice05Parent02 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice05Parent02_pin05_coverage

theorem slice05Parent02_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice05Parent02 6).all (fun inserted =>
      (parentRouteKeys slice05Parent02 Slice05Routes).contains
        (candidateKey slice05Parent02 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice05Parent02 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice05Parent02_pin06_coverage

theorem slice05Parent02_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice05Parent02 7).all (fun inserted =>
      (parentRouteKeys slice05Parent02 Slice05Routes).contains
        (candidateKey slice05Parent02 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice05Parent02 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice05Parent02_pin07_coverage

theorem slice05Parent02_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice05Parent02 8).all (fun inserted =>
      (parentRouteKeys slice05Parent02 Slice05Routes).contains
        (candidateKey slice05Parent02 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice05Parent02 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice05Parent02_pin08_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
