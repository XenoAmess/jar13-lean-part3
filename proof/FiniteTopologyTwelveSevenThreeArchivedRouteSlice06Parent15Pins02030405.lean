module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice06Parent15
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice06Parent15_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice06Parent15 2).all (fun inserted =>
      (parentRouteKeys slice06Parent15 Slice06Routes).contains
        (candidateKey slice06Parent15 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice06Parent15 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice06Parent15_pin02_coverage

theorem slice06Parent15_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice06Parent15 3).all (fun inserted =>
      (parentRouteKeys slice06Parent15 Slice06Routes).contains
        (candidateKey slice06Parent15 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice06Parent15 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice06Parent15_pin03_coverage

theorem slice06Parent15_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice06Parent15 4).all (fun inserted =>
      (parentRouteKeys slice06Parent15 Slice06Routes).contains
        (candidateKey slice06Parent15 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice06Parent15 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice06Parent15_pin04_coverage

theorem slice06Parent15_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice06Parent15 5).all (fun inserted =>
      (parentRouteKeys slice06Parent15 Slice06Routes).contains
        (candidateKey slice06Parent15 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice06Parent15 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice06Parent15_pin05_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
