module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice01Parent00
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice01Parent00_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice01Parent00 1).all (fun inserted =>
      (parentRouteKeys slice01Parent00 Slice01Routes).contains
        (candidateKey slice01Parent00 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice01Parent00 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice01Parent00_pin01_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
