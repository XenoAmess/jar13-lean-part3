module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice18Parent12
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice18Parent12_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice18Parent12 3).all (fun inserted =>
      (parentRouteKeys slice18Parent12 Slice18Routes).contains
        (candidateKey slice18Parent12 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice18Parent12 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice18Parent12_pin03_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
