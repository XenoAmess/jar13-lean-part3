module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice01Parent07
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice01Parent07_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice01Parent07 7).all (fun inserted =>
      (parentRouteKeys slice01Parent07 Slice01Routes).contains
        (candidateKey slice01Parent07 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice01Parent07 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice01Parent07_pin07_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
