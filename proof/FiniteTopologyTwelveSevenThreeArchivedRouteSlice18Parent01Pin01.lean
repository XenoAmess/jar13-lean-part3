module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice18Parent01
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice18Parent01_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice18Parent01 1).all (fun inserted =>
      (parentRouteKeys slice18Parent01 Slice18Routes).contains
        (candidateKey slice18Parent01 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice18Parent01 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice18Parent01_pin01_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
