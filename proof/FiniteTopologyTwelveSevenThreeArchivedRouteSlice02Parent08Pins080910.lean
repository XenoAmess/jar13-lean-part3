module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice02Parent08
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice02Parent08_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice02Parent08 8).all (fun inserted =>
      (parentRouteKeys slice02Parent08 Slice02Routes).contains
        (candidateKey slice02Parent08 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice02Parent08 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice02Parent08_pin08_coverage

theorem slice02Parent08_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice02Parent08 9).all (fun inserted =>
      (parentRouteKeys slice02Parent08 Slice02Routes).contains
        (candidateKey slice02Parent08 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice02Parent08 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice02Parent08_pin09_coverage

theorem slice02Parent08_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice02Parent08 10).all (fun inserted =>
      (parentRouteKeys slice02Parent08 Slice02Routes).contains
        (candidateKey slice02Parent08 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice02Parent08 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice02Parent08_pin10_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
