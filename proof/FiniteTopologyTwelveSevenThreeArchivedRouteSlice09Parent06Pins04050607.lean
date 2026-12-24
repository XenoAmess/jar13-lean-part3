module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice09Parent06
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice09Parent06_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice09Parent06 4).all (fun inserted =>
      (parentRouteKeys slice09Parent06 Slice09Routes).contains
        (candidateKey slice09Parent06 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice09Parent06 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice09Parent06_pin04_coverage

theorem slice09Parent06_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice09Parent06 5).all (fun inserted =>
      (parentRouteKeys slice09Parent06 Slice09Routes).contains
        (candidateKey slice09Parent06 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice09Parent06 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice09Parent06_pin05_coverage

theorem slice09Parent06_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice09Parent06 6).all (fun inserted =>
      (parentRouteKeys slice09Parent06 Slice09Routes).contains
        (candidateKey slice09Parent06 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice09Parent06 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice09Parent06_pin06_coverage

theorem slice09Parent06_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice09Parent06 7).all (fun inserted =>
      (parentRouteKeys slice09Parent06 Slice09Routes).contains
        (candidateKey slice09Parent06 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice09Parent06 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice09Parent06_pin07_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
