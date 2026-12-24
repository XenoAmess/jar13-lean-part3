module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice07Parent05
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice07Parent05_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice07Parent05 3).all (fun inserted =>
      (parentRouteKeys slice07Parent05 Slice07Routes).contains
        (candidateKey slice07Parent05 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice07Parent05 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice07Parent05_pin03_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
