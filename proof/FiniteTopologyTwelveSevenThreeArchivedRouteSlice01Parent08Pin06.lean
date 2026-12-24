module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice01Parent08
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice01Parent08_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice01Parent08 6).all (fun inserted =>
      (parentRouteKeys slice01Parent08 Slice01Routes).contains
        (candidateKey slice01Parent08 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice01Parent08 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice01Parent08_pin06_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
