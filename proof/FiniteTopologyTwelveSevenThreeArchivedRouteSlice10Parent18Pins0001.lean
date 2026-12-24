module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice10Parent18
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice10Parent18_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice10Parent18 0).all (fun inserted =>
      (parentRouteKeys slice10Parent18 Slice10Routes).contains
        (candidateKey slice10Parent18 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice10Parent18 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice10Parent18_pin00_coverage

theorem slice10Parent18_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice10Parent18 1).all (fun inserted =>
      (parentRouteKeys slice10Parent18 Slice10Routes).contains
        (candidateKey slice10Parent18 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice10Parent18 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice10Parent18_pin01_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
