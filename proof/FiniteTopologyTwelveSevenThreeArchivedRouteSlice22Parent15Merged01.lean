module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice22Parent15Merged00
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice22Parent15_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent15 5).all (fun inserted =>
      (parentRouteKeys slice22Parent15 Slice22Routes).contains
        (candidateKey slice22Parent15 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent15 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent15_pin05_coverage

theorem slice22Parent15_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent15 6).all (fun inserted =>
      (parentRouteKeys slice22Parent15 Slice22Routes).contains
        (candidateKey slice22Parent15 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent15 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent15_pin06_coverage

theorem slice22Parent15_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent15 7).all (fun inserted =>
      (parentRouteKeys slice22Parent15 Slice22Routes).contains
        (candidateKey slice22Parent15 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent15 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent15_pin07_coverage

theorem slice22Parent15_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent15 8).all (fun inserted =>
      (parentRouteKeys slice22Parent15 Slice22Routes).contains
        (candidateKey slice22Parent15 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent15 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent15_pin08_coverage

theorem slice22Parent15_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent15 9).all (fun inserted =>
      (parentRouteKeys slice22Parent15 Slice22Routes).contains
        (candidateKey slice22Parent15 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent15 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent15_pin09_coverage

theorem slice22Parent15_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent15 10).all (fun inserted =>
      (parentRouteKeys slice22Parent15 Slice22Routes).contains
        (candidateKey slice22Parent15 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent15 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent15_pin10_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
