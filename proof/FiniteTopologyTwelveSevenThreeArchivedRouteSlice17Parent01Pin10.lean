module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice17Parent01
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice17Parent01_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice17Parent01 10).all (fun inserted =>
      (parentRouteKeys slice17Parent01 Slice17Routes).contains
        (candidateKey slice17Parent01 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice17Parent01 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice17Parent01_pin10_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
