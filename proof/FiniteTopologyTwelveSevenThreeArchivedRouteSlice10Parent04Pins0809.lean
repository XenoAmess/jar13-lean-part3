module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice10Parent04
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice10Parent04_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice10Parent04 8).all (fun inserted =>
      (parentRouteKeys slice10Parent04 Slice10Routes).contains
        (candidateKey slice10Parent04 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice10Parent04 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice10Parent04_pin08_coverage

theorem slice10Parent04_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice10Parent04 9).all (fun inserted =>
      (parentRouteKeys slice10Parent04 Slice10Routes).contains
        (candidateKey slice10Parent04 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice10Parent04 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice10Parent04_pin09_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
