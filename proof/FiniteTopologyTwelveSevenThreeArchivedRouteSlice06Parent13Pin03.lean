module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice06Parent13
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice06Parent13_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice06Parent13 3).all (fun inserted =>
      (parentRouteKeys slice06Parent13 Slice06Routes).contains
        (candidateKey slice06Parent13 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice06Parent13 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice06Parent13_pin03_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
