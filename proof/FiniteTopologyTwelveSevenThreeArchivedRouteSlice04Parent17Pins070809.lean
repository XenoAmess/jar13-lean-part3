module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice04Parent17
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice04Parent17_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice04Parent17 7).all (fun inserted =>
      (parentRouteKeys slice04Parent17 Slice04Routes).contains
        (candidateKey slice04Parent17 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice04Parent17 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice04Parent17_pin07_coverage

theorem slice04Parent17_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice04Parent17 8).all (fun inserted =>
      (parentRouteKeys slice04Parent17 Slice04Routes).contains
        (candidateKey slice04Parent17 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice04Parent17 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice04Parent17_pin08_coverage

theorem slice04Parent17_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice04Parent17 9).all (fun inserted =>
      (parentRouteKeys slice04Parent17 Slice04Routes).contains
        (candidateKey slice04Parent17 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice04Parent17 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice04Parent17_pin09_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
