module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice10Parent13
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice10Parent13_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice10Parent13 7).all (fun inserted =>
      (parentRouteKeys slice10Parent13 Slice10Routes).contains
        (candidateKey slice10Parent13 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice10Parent13 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice10Parent13_pin07_coverage

theorem slice10Parent13_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice10Parent13 8).all (fun inserted =>
      (parentRouteKeys slice10Parent13 Slice10Routes).contains
        (candidateKey slice10Parent13 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice10Parent13 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice10Parent13_pin08_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
