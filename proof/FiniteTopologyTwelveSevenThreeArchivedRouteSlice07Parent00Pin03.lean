module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice07Parent00
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice07Parent00_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice07Parent00 3).all (fun inserted =>
      (parentRouteKeys slice07Parent00 Slice07Routes).contains
        (candidateKey slice07Parent00 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice07Parent00 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice07Parent00_pin03_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
