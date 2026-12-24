module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice22Parent14Merged00
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice22Parent14_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent14 5).all (fun inserted =>
      (parentRouteKeys slice22Parent14 Slice22Routes).contains
        (candidateKey slice22Parent14 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent14 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent14_pin05_coverage

theorem slice22Parent14_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent14 6).all (fun inserted =>
      (parentRouteKeys slice22Parent14 Slice22Routes).contains
        (candidateKey slice22Parent14 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent14 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent14_pin06_coverage

theorem slice22Parent14_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent14 7).all (fun inserted =>
      (parentRouteKeys slice22Parent14 Slice22Routes).contains
        (candidateKey slice22Parent14 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent14 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent14_pin07_coverage

theorem slice22Parent14_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent14 8).all (fun inserted =>
      (parentRouteKeys slice22Parent14 Slice22Routes).contains
        (candidateKey slice22Parent14 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent14 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent14_pin08_coverage

theorem slice22Parent14_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent14 9).all (fun inserted =>
      (parentRouteKeys slice22Parent14 Slice22Routes).contains
        (candidateKey slice22Parent14 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent14 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent14_pin09_coverage

theorem slice22Parent14_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent14 10).all (fun inserted =>
      (parentRouteKeys slice22Parent14 Slice22Routes).contains
        (candidateKey slice22Parent14 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent14 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent14_pin10_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
