module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice17Parent17
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice17Parent17_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice17Parent17 1).all (fun inserted =>
      (parentRouteKeys slice17Parent17 Slice17Routes).contains
        (candidateKey slice17Parent17 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice17Parent17 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice17Parent17_pin01_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
