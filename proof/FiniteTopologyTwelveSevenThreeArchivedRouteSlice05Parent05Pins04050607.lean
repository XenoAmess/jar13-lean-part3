module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice05Parent05
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice05Parent05_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice05Parent05 4).all (fun inserted =>
      (parentRouteKeys slice05Parent05 Slice05Routes).contains
        (candidateKey slice05Parent05 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice05Parent05 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice05Parent05_pin04_coverage

theorem slice05Parent05_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice05Parent05 5).all (fun inserted =>
      (parentRouteKeys slice05Parent05 Slice05Routes).contains
        (candidateKey slice05Parent05 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice05Parent05 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice05Parent05_pin05_coverage

theorem slice05Parent05_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice05Parent05 6).all (fun inserted =>
      (parentRouteKeys slice05Parent05 Slice05Routes).contains
        (candidateKey slice05Parent05 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice05Parent05 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice05Parent05_pin06_coverage

theorem slice05Parent05_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice05Parent05 7).all (fun inserted =>
      (parentRouteKeys slice05Parent05 Slice05Routes).contains
        (candidateKey slice05Parent05 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice05Parent05 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice05Parent05_pin07_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
