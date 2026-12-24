module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice05Parent13
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice05Parent13_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice05Parent13 3).all (fun inserted =>
      (parentRouteKeys slice05Parent13 Slice05Routes).contains
        (candidateKey slice05Parent13 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice05Parent13 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice05Parent13_pin03_coverage

theorem slice05Parent13_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice05Parent13 4).all (fun inserted =>
      (parentRouteKeys slice05Parent13 Slice05Routes).contains
        (candidateKey slice05Parent13 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice05Parent13 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice05Parent13_pin04_coverage

theorem slice05Parent13_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice05Parent13 5).all (fun inserted =>
      (parentRouteKeys slice05Parent13 Slice05Routes).contains
        (candidateKey slice05Parent13 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice05Parent13 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice05Parent13_pin05_coverage

theorem slice05Parent13_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice05Parent13 6).all (fun inserted =>
      (parentRouteKeys slice05Parent13 Slice05Routes).contains
        (candidateKey slice05Parent13 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice05Parent13 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice05Parent13_pin06_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
