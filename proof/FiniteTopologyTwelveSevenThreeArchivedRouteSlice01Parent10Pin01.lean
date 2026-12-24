module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice01Parent10
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice01Parent10_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice01Parent10 1).all (fun inserted =>
      (parentRouteKeys slice01Parent10 Slice01Routes).contains
        (candidateKey slice01Parent10 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice01Parent10 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice01Parent10_pin01_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
