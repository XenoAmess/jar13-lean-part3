module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice14Parent00
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice14Parent00_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice14Parent00 3).all (fun inserted =>
      (parentRouteKeys slice14Parent00 Slice14Routes).contains
        (candidateKey slice14Parent00 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice14Parent00 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice14Parent00_pin03_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
