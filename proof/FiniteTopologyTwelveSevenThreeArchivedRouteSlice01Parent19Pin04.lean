module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice01Parent19
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice01Parent19_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice01Parent19 4).all (fun inserted =>
      (parentRouteKeys slice01Parent19 Slice01Routes).contains
        (candidateKey slice01Parent19 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice01Parent19 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice01Parent19_pin04_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
