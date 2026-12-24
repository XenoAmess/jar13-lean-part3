module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice01Parent02
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice01Parent02_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice01Parent02 10).all (fun inserted =>
      (parentRouteKeys slice01Parent02 Slice01Routes).contains
        (candidateKey slice01Parent02 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice01Parent02 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice01Parent02_pin10_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
