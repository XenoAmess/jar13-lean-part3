module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice03Parent05
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice03Parent05_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice03Parent05 4).all (fun inserted =>
      (parentRouteKeys slice03Parent05 Slice03Routes).contains
        (candidateKey slice03Parent05 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice03Parent05 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice03Parent05_pin04_coverage

theorem slice03Parent05_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice03Parent05 5).all (fun inserted =>
      (parentRouteKeys slice03Parent05 Slice03Routes).contains
        (candidateKey slice03Parent05 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice03Parent05 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice03Parent05_pin05_coverage

theorem slice03Parent05_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice03Parent05 6).all (fun inserted =>
      (parentRouteKeys slice03Parent05 Slice03Routes).contains
        (candidateKey slice03Parent05 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice03Parent05 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice03Parent05_pin06_coverage

theorem slice03Parent05_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice03Parent05 7).all (fun inserted =>
      (parentRouteKeys slice03Parent05 Slice03Routes).contains
        (candidateKey slice03Parent05 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice03Parent05 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice03Parent05_pin07_coverage

theorem slice03Parent05_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice03Parent05 8).all (fun inserted =>
      (parentRouteKeys slice03Parent05 Slice03Routes).contains
        (candidateKey slice03Parent05 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice03Parent05 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice03Parent05_pin08_coverage

theorem slice03Parent05_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice03Parent05 9).all (fun inserted =>
      (parentRouteKeys slice03Parent05 Slice03Routes).contains
        (candidateKey slice03Parent05 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice03Parent05 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice03Parent05_pin09_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
