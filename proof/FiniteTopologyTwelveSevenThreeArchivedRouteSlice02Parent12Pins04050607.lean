module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice02Parent12
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice02Parent12_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice02Parent12 4).all (fun inserted =>
      (parentRouteKeys slice02Parent12 Slice02Routes).contains
        (candidateKey slice02Parent12 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice02Parent12 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice02Parent12_pin04_coverage

theorem slice02Parent12_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice02Parent12 5).all (fun inserted =>
      (parentRouteKeys slice02Parent12 Slice02Routes).contains
        (candidateKey slice02Parent12 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice02Parent12 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice02Parent12_pin05_coverage

theorem slice02Parent12_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice02Parent12 6).all (fun inserted =>
      (parentRouteKeys slice02Parent12 Slice02Routes).contains
        (candidateKey slice02Parent12 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice02Parent12 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice02Parent12_pin06_coverage

theorem slice02Parent12_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice02Parent12 7).all (fun inserted =>
      (parentRouteKeys slice02Parent12 Slice02Routes).contains
        (candidateKey slice02Parent12 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice02Parent12 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice02Parent12_pin07_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
