module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice09Parent17
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice09Parent17_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice09Parent17 4).all (fun inserted =>
      (parentRouteKeys slice09Parent17 Slice09Routes).contains
        (candidateKey slice09Parent17 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice09Parent17 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice09Parent17_pin04_coverage

theorem slice09Parent17_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice09Parent17 5).all (fun inserted =>
      (parentRouteKeys slice09Parent17 Slice09Routes).contains
        (candidateKey slice09Parent17 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice09Parent17 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice09Parent17_pin05_coverage

theorem slice09Parent17_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice09Parent17 6).all (fun inserted =>
      (parentRouteKeys slice09Parent17 Slice09Routes).contains
        (candidateKey slice09Parent17 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice09Parent17 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice09Parent17_pin06_coverage

theorem slice09Parent17_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice09Parent17 7).all (fun inserted =>
      (parentRouteKeys slice09Parent17 Slice09Routes).contains
        (candidateKey slice09Parent17 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice09Parent17 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice09Parent17_pin07_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
