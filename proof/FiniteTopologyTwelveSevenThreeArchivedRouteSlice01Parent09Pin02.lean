module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice01Parent09
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice01Parent09_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice01Parent09 2).all (fun inserted =>
      (parentRouteKeys slice01Parent09 Slice01Routes).contains
        (candidateKey slice01Parent09 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice01Parent09 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice01Parent09_pin02_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
