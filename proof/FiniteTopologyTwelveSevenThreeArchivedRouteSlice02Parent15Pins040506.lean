module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice02Parent15
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice02Parent15_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice02Parent15 4).all (fun inserted =>
      (parentRouteKeys slice02Parent15 Slice02Routes).contains
        (candidateKey slice02Parent15 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice02Parent15 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice02Parent15_pin04_coverage

theorem slice02Parent15_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice02Parent15 5).all (fun inserted =>
      (parentRouteKeys slice02Parent15 Slice02Routes).contains
        (candidateKey slice02Parent15 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice02Parent15 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice02Parent15_pin05_coverage

theorem slice02Parent15_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice02Parent15 6).all (fun inserted =>
      (parentRouteKeys slice02Parent15 Slice02Routes).contains
        (candidateKey slice02Parent15 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice02Parent15 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice02Parent15_pin06_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
