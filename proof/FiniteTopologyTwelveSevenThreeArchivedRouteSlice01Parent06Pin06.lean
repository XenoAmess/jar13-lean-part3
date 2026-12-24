module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice01Parent06
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice01Parent06_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice01Parent06 6).all (fun inserted =>
      (parentRouteKeys slice01Parent06 Slice01Routes).contains
        (candidateKey slice01Parent06 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice01Parent06 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice01Parent06_pin06_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
