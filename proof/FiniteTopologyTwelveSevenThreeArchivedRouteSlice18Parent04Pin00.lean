module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice18Parent04
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice18Parent04_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice18Parent04 0).all (fun inserted =>
      (parentRouteKeys slice18Parent04 Slice18Routes).contains
        (candidateKey slice18Parent04 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice18Parent04 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice18Parent04_pin00_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
