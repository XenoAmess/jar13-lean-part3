module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice04Parent08
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice04Parent08_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice04Parent08 4).all (fun inserted =>
      (parentRouteKeys slice04Parent08 Slice04Routes).contains
        (candidateKey slice04Parent08 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice04Parent08 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice04Parent08_pin04_coverage

theorem slice04Parent08_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice04Parent08 5).all (fun inserted =>
      (parentRouteKeys slice04Parent08 Slice04Routes).contains
        (candidateKey slice04Parent08 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice04Parent08 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice04Parent08_pin05_coverage

theorem slice04Parent08_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice04Parent08 6).all (fun inserted =>
      (parentRouteKeys slice04Parent08 Slice04Routes).contains
        (candidateKey slice04Parent08 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice04Parent08 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice04Parent08_pin06_coverage

theorem slice04Parent08_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice04Parent08 7).all (fun inserted =>
      (parentRouteKeys slice04Parent08 Slice04Routes).contains
        (candidateKey slice04Parent08 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice04Parent08 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice04Parent08_pin07_coverage

theorem slice04Parent08_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice04Parent08 8).all (fun inserted =>
      (parentRouteKeys slice04Parent08 Slice04Routes).contains
        (candidateKey slice04Parent08 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice04Parent08 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice04Parent08_pin08_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
