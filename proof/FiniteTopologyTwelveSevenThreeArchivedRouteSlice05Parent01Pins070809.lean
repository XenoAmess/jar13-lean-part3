module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice05Parent01
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice05Parent01_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice05Parent01 7).all (fun inserted =>
      (parentRouteKeys slice05Parent01 Slice05Routes).contains
        (candidateKey slice05Parent01 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice05Parent01 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice05Parent01_pin07_coverage

theorem slice05Parent01_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice05Parent01 8).all (fun inserted =>
      (parentRouteKeys slice05Parent01 Slice05Routes).contains
        (candidateKey slice05Parent01 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice05Parent01 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice05Parent01_pin08_coverage

theorem slice05Parent01_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice05Parent01 9).all (fun inserted =>
      (parentRouteKeys slice05Parent01 Slice05Routes).contains
        (candidateKey slice05Parent01 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice05Parent01 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice05Parent01_pin09_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
