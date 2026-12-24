module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice13Parent09
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice13Parent09_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice13Parent09 4).all (fun inserted =>
      (parentRouteKeys slice13Parent09 Slice13Routes).contains
        (candidateKey slice13Parent09 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice13Parent09 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice13Parent09_pin04_coverage

theorem slice13Parent09_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice13Parent09 5).all (fun inserted =>
      (parentRouteKeys slice13Parent09 Slice13Routes).contains
        (candidateKey slice13Parent09 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice13Parent09 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice13Parent09_pin05_coverage

theorem slice13Parent09_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice13Parent09 6).all (fun inserted =>
      (parentRouteKeys slice13Parent09 Slice13Routes).contains
        (candidateKey slice13Parent09 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice13Parent09 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice13Parent09_pin06_coverage

theorem slice13Parent09_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice13Parent09 7).all (fun inserted =>
      (parentRouteKeys slice13Parent09 Slice13Routes).contains
        (candidateKey slice13Parent09 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice13Parent09 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice13Parent09_pin07_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
