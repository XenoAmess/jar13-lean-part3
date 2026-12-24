module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice04Parent04
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice04Parent04_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice04Parent04 4).all (fun inserted =>
      (parentRouteKeys slice04Parent04 Slice04Routes).contains
        (candidateKey slice04Parent04 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice04Parent04 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice04Parent04_pin04_coverage

theorem slice04Parent04_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice04Parent04 5).all (fun inserted =>
      (parentRouteKeys slice04Parent04 Slice04Routes).contains
        (candidateKey slice04Parent04 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice04Parent04 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice04Parent04_pin05_coverage

theorem slice04Parent04_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice04Parent04 6).all (fun inserted =>
      (parentRouteKeys slice04Parent04 Slice04Routes).contains
        (candidateKey slice04Parent04 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice04Parent04 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice04Parent04_pin06_coverage

theorem slice04Parent04_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice04Parent04 7).all (fun inserted =>
      (parentRouteKeys slice04Parent04 Slice04Routes).contains
        (candidateKey slice04Parent04 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice04Parent04 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice04Parent04_pin07_coverage

theorem slice04Parent04_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice04Parent04 8).all (fun inserted =>
      (parentRouteKeys slice04Parent04 Slice04Routes).contains
        (candidateKey slice04Parent04 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice04Parent04 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice04Parent04_pin08_coverage

theorem slice04Parent04_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice04Parent04 9).all (fun inserted =>
      (parentRouteKeys slice04Parent04 Slice04Routes).contains
        (candidateKey slice04Parent04 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice04Parent04 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice04Parent04_pin09_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
