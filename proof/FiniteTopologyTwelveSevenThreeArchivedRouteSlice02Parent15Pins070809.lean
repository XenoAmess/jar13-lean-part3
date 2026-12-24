module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice02Parent15
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice02Parent15_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice02Parent15 7).all (fun inserted =>
      (parentRouteKeys slice02Parent15 Slice02Routes).contains
        (candidateKey slice02Parent15 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice02Parent15 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice02Parent15_pin07_coverage

theorem slice02Parent15_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice02Parent15 8).all (fun inserted =>
      (parentRouteKeys slice02Parent15 Slice02Routes).contains
        (candidateKey slice02Parent15 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice02Parent15 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice02Parent15_pin08_coverage

theorem slice02Parent15_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice02Parent15 9).all (fun inserted =>
      (parentRouteKeys slice02Parent15 Slice02Routes).contains
        (candidateKey slice02Parent15 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice02Parent15 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice02Parent15_pin09_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
