module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice05Parent04
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice05Parent04_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice05Parent04 3).all (fun inserted =>
      (parentRouteKeys slice05Parent04 Slice05Routes).contains
        (candidateKey slice05Parent04 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice05Parent04 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice05Parent04_pin03_coverage

theorem slice05Parent04_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice05Parent04 4).all (fun inserted =>
      (parentRouteKeys slice05Parent04 Slice05Routes).contains
        (candidateKey slice05Parent04 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice05Parent04 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice05Parent04_pin04_coverage

theorem slice05Parent04_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice05Parent04 5).all (fun inserted =>
      (parentRouteKeys slice05Parent04 Slice05Routes).contains
        (candidateKey slice05Parent04 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice05Parent04 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice05Parent04_pin05_coverage

theorem slice05Parent04_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice05Parent04 6).all (fun inserted =>
      (parentRouteKeys slice05Parent04 Slice05Routes).contains
        (candidateKey slice05Parent04 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice05Parent04 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice05Parent04_pin06_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
