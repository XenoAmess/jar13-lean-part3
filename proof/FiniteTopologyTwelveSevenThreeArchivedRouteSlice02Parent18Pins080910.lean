module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice02Parent18
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice02Parent18_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice02Parent18 8).all (fun inserted =>
      (parentRouteKeys slice02Parent18 Slice02Routes).contains
        (candidateKey slice02Parent18 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice02Parent18 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice02Parent18_pin08_coverage

theorem slice02Parent18_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice02Parent18 9).all (fun inserted =>
      (parentRouteKeys slice02Parent18 Slice02Routes).contains
        (candidateKey slice02Parent18 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice02Parent18 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice02Parent18_pin09_coverage

theorem slice02Parent18_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice02Parent18 10).all (fun inserted =>
      (parentRouteKeys slice02Parent18 Slice02Routes).contains
        (candidateKey slice02Parent18 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice02Parent18 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice02Parent18_pin10_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
