module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice03Parent09
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice03Parent09_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice03Parent09 4).all (fun inserted =>
      (parentRouteKeys slice03Parent09 Slice03Routes).contains
        (candidateKey slice03Parent09 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice03Parent09 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice03Parent09_pin04_coverage

theorem slice03Parent09_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice03Parent09 5).all (fun inserted =>
      (parentRouteKeys slice03Parent09 Slice03Routes).contains
        (candidateKey slice03Parent09 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice03Parent09 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice03Parent09_pin05_coverage

theorem slice03Parent09_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice03Parent09 6).all (fun inserted =>
      (parentRouteKeys slice03Parent09 Slice03Routes).contains
        (candidateKey slice03Parent09 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice03Parent09 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice03Parent09_pin06_coverage

theorem slice03Parent09_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice03Parent09 7).all (fun inserted =>
      (parentRouteKeys slice03Parent09 Slice03Routes).contains
        (candidateKey slice03Parent09 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice03Parent09 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice03Parent09_pin07_coverage

theorem slice03Parent09_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice03Parent09 8).all (fun inserted =>
      (parentRouteKeys slice03Parent09 Slice03Routes).contains
        (candidateKey slice03Parent09 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice03Parent09 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice03Parent09_pin08_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
