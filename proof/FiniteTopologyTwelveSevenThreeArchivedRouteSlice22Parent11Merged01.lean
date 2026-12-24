module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice22Parent11Merged00
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice22Parent11_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent11 5).all (fun inserted =>
      (parentRouteKeys slice22Parent11 Slice22Routes).contains
        (candidateKey slice22Parent11 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent11 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent11_pin05_coverage

theorem slice22Parent11_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent11 6).all (fun inserted =>
      (parentRouteKeys slice22Parent11 Slice22Routes).contains
        (candidateKey slice22Parent11 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent11 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent11_pin06_coverage

theorem slice22Parent11_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent11 7).all (fun inserted =>
      (parentRouteKeys slice22Parent11 Slice22Routes).contains
        (candidateKey slice22Parent11 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent11 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent11_pin07_coverage

theorem slice22Parent11_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent11 8).all (fun inserted =>
      (parentRouteKeys slice22Parent11 Slice22Routes).contains
        (candidateKey slice22Parent11 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent11 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent11_pin08_coverage

theorem slice22Parent11_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent11 9).all (fun inserted =>
      (parentRouteKeys slice22Parent11 Slice22Routes).contains
        (candidateKey slice22Parent11 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent11 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent11_pin09_coverage

theorem slice22Parent11_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent11 10).all (fun inserted =>
      (parentRouteKeys slice22Parent11 Slice22Routes).contains
        (candidateKey slice22Parent11 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent11 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent11_pin10_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
