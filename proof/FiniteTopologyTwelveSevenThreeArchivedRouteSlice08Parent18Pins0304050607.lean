module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice08Parent18
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice08Parent18_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice08Parent18 3).all (fun inserted =>
      (parentRouteKeys slice08Parent18 Slice08Routes).contains
        (candidateKey slice08Parent18 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice08Parent18 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice08Parent18_pin03_coverage

theorem slice08Parent18_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice08Parent18 4).all (fun inserted =>
      (parentRouteKeys slice08Parent18 Slice08Routes).contains
        (candidateKey slice08Parent18 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice08Parent18 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice08Parent18_pin04_coverage

theorem slice08Parent18_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice08Parent18 5).all (fun inserted =>
      (parentRouteKeys slice08Parent18 Slice08Routes).contains
        (candidateKey slice08Parent18 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice08Parent18 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice08Parent18_pin05_coverage

theorem slice08Parent18_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice08Parent18 6).all (fun inserted =>
      (parentRouteKeys slice08Parent18 Slice08Routes).contains
        (candidateKey slice08Parent18 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice08Parent18 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice08Parent18_pin06_coverage

theorem slice08Parent18_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice08Parent18 7).all (fun inserted =>
      (parentRouteKeys slice08Parent18 Slice08Routes).contains
        (candidateKey slice08Parent18 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice08Parent18 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice08Parent18_pin07_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
