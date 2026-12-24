module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice10Parent17
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice10Parent17_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice10Parent17 4).all (fun inserted =>
      (parentRouteKeys slice10Parent17 Slice10Routes).contains
        (candidateKey slice10Parent17 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice10Parent17 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice10Parent17_pin04_coverage

theorem slice10Parent17_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice10Parent17 5).all (fun inserted =>
      (parentRouteKeys slice10Parent17 Slice10Routes).contains
        (candidateKey slice10Parent17 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice10Parent17 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice10Parent17_pin05_coverage

theorem slice10Parent17_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice10Parent17 6).all (fun inserted =>
      (parentRouteKeys slice10Parent17 Slice10Routes).contains
        (candidateKey slice10Parent17 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice10Parent17 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice10Parent17_pin06_coverage

theorem slice10Parent17_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice10Parent17 7).all (fun inserted =>
      (parentRouteKeys slice10Parent17 Slice10Routes).contains
        (candidateKey slice10Parent17 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice10Parent17 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice10Parent17_pin07_coverage

theorem slice10Parent17_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice10Parent17 8).all (fun inserted =>
      (parentRouteKeys slice10Parent17 Slice10Routes).contains
        (candidateKey slice10Parent17 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice10Parent17 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice10Parent17_pin08_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
