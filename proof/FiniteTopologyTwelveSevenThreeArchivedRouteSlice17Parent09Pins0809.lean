module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice17Parent09
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice17Parent09_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice17Parent09 8).all (fun inserted =>
      (parentRouteKeys slice17Parent09 Slice17Routes).contains
        (candidateKey slice17Parent09 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice17Parent09 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice17Parent09_pin08_coverage

theorem slice17Parent09_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice17Parent09 9).all (fun inserted =>
      (parentRouteKeys slice17Parent09 Slice17Routes).contains
        (candidateKey slice17Parent09 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice17Parent09 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice17Parent09_pin09_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
