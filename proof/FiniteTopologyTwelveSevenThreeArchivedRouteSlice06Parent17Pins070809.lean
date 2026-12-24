module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice06Parent17
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice06Parent17_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice06Parent17 7).all (fun inserted =>
      (parentRouteKeys slice06Parent17 Slice06Routes).contains
        (candidateKey slice06Parent17 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice06Parent17 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice06Parent17_pin07_coverage

theorem slice06Parent17_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice06Parent17 8).all (fun inserted =>
      (parentRouteKeys slice06Parent17 Slice06Routes).contains
        (candidateKey slice06Parent17 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice06Parent17 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice06Parent17_pin08_coverage

theorem slice06Parent17_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice06Parent17 9).all (fun inserted =>
      (parentRouteKeys slice06Parent17 Slice06Routes).contains
        (candidateKey slice06Parent17 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice06Parent17 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice06Parent17_pin09_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
