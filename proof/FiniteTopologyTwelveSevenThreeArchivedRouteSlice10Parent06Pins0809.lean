module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice10Parent06
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice10Parent06_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice10Parent06 8).all (fun inserted =>
      (parentRouteKeys slice10Parent06 Slice10Routes).contains
        (candidateKey slice10Parent06 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice10Parent06 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice10Parent06_pin08_coverage

theorem slice10Parent06_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice10Parent06 9).all (fun inserted =>
      (parentRouteKeys slice10Parent06 Slice10Routes).contains
        (candidateKey slice10Parent06 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice10Parent06 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice10Parent06_pin09_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
