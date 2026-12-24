module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice14Parent05
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice14Parent05_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice14Parent05 7).all (fun inserted =>
      (parentRouteKeys slice14Parent05 Slice14Routes).contains
        (candidateKey slice14Parent05 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice14Parent05 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice14Parent05_pin07_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
