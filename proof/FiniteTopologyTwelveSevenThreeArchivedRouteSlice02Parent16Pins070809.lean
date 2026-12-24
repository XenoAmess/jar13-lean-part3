module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice02Parent16
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice02Parent16_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice02Parent16 7).all (fun inserted =>
      (parentRouteKeys slice02Parent16 Slice02Routes).contains
        (candidateKey slice02Parent16 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice02Parent16 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice02Parent16_pin07_coverage

theorem slice02Parent16_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice02Parent16 8).all (fun inserted =>
      (parentRouteKeys slice02Parent16 Slice02Routes).contains
        (candidateKey slice02Parent16 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice02Parent16 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice02Parent16_pin08_coverage

theorem slice02Parent16_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice02Parent16 9).all (fun inserted =>
      (parentRouteKeys slice02Parent16 Slice02Routes).contains
        (candidateKey slice02Parent16 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice02Parent16 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice02Parent16_pin09_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
