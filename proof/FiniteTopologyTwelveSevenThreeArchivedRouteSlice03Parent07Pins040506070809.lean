module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice03Parent07
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice03Parent07_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice03Parent07 4).all (fun inserted =>
      (parentRouteKeys slice03Parent07 Slice03Routes).contains
        (candidateKey slice03Parent07 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice03Parent07 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice03Parent07_pin04_coverage

theorem slice03Parent07_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice03Parent07 5).all (fun inserted =>
      (parentRouteKeys slice03Parent07 Slice03Routes).contains
        (candidateKey slice03Parent07 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice03Parent07 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice03Parent07_pin05_coverage

theorem slice03Parent07_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice03Parent07 6).all (fun inserted =>
      (parentRouteKeys slice03Parent07 Slice03Routes).contains
        (candidateKey slice03Parent07 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice03Parent07 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice03Parent07_pin06_coverage

theorem slice03Parent07_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice03Parent07 7).all (fun inserted =>
      (parentRouteKeys slice03Parent07 Slice03Routes).contains
        (candidateKey slice03Parent07 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice03Parent07 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice03Parent07_pin07_coverage

theorem slice03Parent07_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice03Parent07 8).all (fun inserted =>
      (parentRouteKeys slice03Parent07 Slice03Routes).contains
        (candidateKey slice03Parent07 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice03Parent07 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice03Parent07_pin08_coverage

theorem slice03Parent07_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice03Parent07 9).all (fun inserted =>
      (parentRouteKeys slice03Parent07 Slice03Routes).contains
        (candidateKey slice03Parent07 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice03Parent07 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice03Parent07_pin09_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
