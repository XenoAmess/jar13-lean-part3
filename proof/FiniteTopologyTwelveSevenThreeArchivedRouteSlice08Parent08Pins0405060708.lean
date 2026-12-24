module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice08Parent08
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice08Parent08_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice08Parent08 4).all (fun inserted =>
      (parentRouteKeys slice08Parent08 Slice08Routes).contains
        (candidateKey slice08Parent08 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice08Parent08 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice08Parent08_pin04_coverage

theorem slice08Parent08_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice08Parent08 5).all (fun inserted =>
      (parentRouteKeys slice08Parent08 Slice08Routes).contains
        (candidateKey slice08Parent08 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice08Parent08 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice08Parent08_pin05_coverage

theorem slice08Parent08_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice08Parent08 6).all (fun inserted =>
      (parentRouteKeys slice08Parent08 Slice08Routes).contains
        (candidateKey slice08Parent08 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice08Parent08 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice08Parent08_pin06_coverage

theorem slice08Parent08_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice08Parent08 7).all (fun inserted =>
      (parentRouteKeys slice08Parent08 Slice08Routes).contains
        (candidateKey slice08Parent08 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice08Parent08 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice08Parent08_pin07_coverage

theorem slice08Parent08_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice08Parent08 8).all (fun inserted =>
      (parentRouteKeys slice08Parent08 Slice08Routes).contains
        (candidateKey slice08Parent08 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice08Parent08 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice08Parent08_pin08_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
