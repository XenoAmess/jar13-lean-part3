module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice02Parent13
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice02Parent13_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice02Parent13 8).all (fun inserted =>
      (parentRouteKeys slice02Parent13 Slice02Routes).contains
        (candidateKey slice02Parent13 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice02Parent13 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice02Parent13_pin08_coverage

theorem slice02Parent13_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice02Parent13 9).all (fun inserted =>
      (parentRouteKeys slice02Parent13 Slice02Routes).contains
        (candidateKey slice02Parent13 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice02Parent13 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice02Parent13_pin09_coverage

theorem slice02Parent13_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice02Parent13 10).all (fun inserted =>
      (parentRouteKeys slice02Parent13 Slice02Routes).contains
        (candidateKey slice02Parent13 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice02Parent13 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice02Parent13_pin10_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
