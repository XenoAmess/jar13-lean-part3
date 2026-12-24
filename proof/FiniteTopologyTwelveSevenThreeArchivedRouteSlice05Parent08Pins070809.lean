module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice05Parent08
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice05Parent08_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice05Parent08 7).all (fun inserted =>
      (parentRouteKeys slice05Parent08 Slice05Routes).contains
        (candidateKey slice05Parent08 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice05Parent08 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice05Parent08_pin07_coverage

theorem slice05Parent08_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice05Parent08 8).all (fun inserted =>
      (parentRouteKeys slice05Parent08 Slice05Routes).contains
        (candidateKey slice05Parent08 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice05Parent08 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice05Parent08_pin08_coverage

theorem slice05Parent08_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice05Parent08 9).all (fun inserted =>
      (parentRouteKeys slice05Parent08 Slice05Routes).contains
        (candidateKey slice05Parent08 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice05Parent08 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice05Parent08_pin09_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
