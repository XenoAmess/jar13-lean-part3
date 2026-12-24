module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice10Parent00
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice10Parent00_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice10Parent00 7).all (fun inserted =>
      (parentRouteKeys slice10Parent00 Slice10Routes).contains
        (candidateKey slice10Parent00 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice10Parent00 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice10Parent00_pin07_coverage

theorem slice10Parent00_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice10Parent00 8).all (fun inserted =>
      (parentRouteKeys slice10Parent00 Slice10Routes).contains
        (candidateKey slice10Parent00 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice10Parent00 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice10Parent00_pin08_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
