module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice06Parent11
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice06Parent11_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice06Parent11 4).all (fun inserted =>
      (parentRouteKeys slice06Parent11 Slice06Routes).contains
        (candidateKey slice06Parent11 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice06Parent11 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice06Parent11_pin04_coverage

theorem slice06Parent11_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice06Parent11 5).all (fun inserted =>
      (parentRouteKeys slice06Parent11 Slice06Routes).contains
        (candidateKey slice06Parent11 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice06Parent11 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice06Parent11_pin05_coverage

theorem slice06Parent11_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice06Parent11 6).all (fun inserted =>
      (parentRouteKeys slice06Parent11 Slice06Routes).contains
        (candidateKey slice06Parent11 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice06Parent11 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice06Parent11_pin06_coverage

theorem slice06Parent11_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice06Parent11 7).all (fun inserted =>
      (parentRouteKeys slice06Parent11 Slice06Routes).contains
        (candidateKey slice06Parent11 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice06Parent11 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice06Parent11_pin07_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
