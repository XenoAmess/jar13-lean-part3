module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice09Parent15
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice09Parent15_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice09Parent15 4).all (fun inserted =>
      (parentRouteKeys slice09Parent15 Slice09Routes).contains
        (candidateKey slice09Parent15 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice09Parent15 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice09Parent15_pin04_coverage

theorem slice09Parent15_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice09Parent15 5).all (fun inserted =>
      (parentRouteKeys slice09Parent15 Slice09Routes).contains
        (candidateKey slice09Parent15 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice09Parent15 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice09Parent15_pin05_coverage

theorem slice09Parent15_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice09Parent15 6).all (fun inserted =>
      (parentRouteKeys slice09Parent15 Slice09Routes).contains
        (candidateKey slice09Parent15 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice09Parent15 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice09Parent15_pin06_coverage

theorem slice09Parent15_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice09Parent15 7).all (fun inserted =>
      (parentRouteKeys slice09Parent15 Slice09Routes).contains
        (candidateKey slice09Parent15 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice09Parent15 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice09Parent15_pin07_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
