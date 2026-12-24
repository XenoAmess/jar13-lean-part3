module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice17Parent04
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice17Parent04_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice17Parent04 0).all (fun inserted =>
      (parentRouteKeys slice17Parent04 Slice17Routes).contains
        (candidateKey slice17Parent04 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice17Parent04 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice17Parent04_pin00_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
