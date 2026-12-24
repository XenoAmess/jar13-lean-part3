module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice13Parent08
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice13Parent08_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice13Parent08 8).all (fun inserted =>
      (parentRouteKeys slice13Parent08 Slice13Routes).contains
        (candidateKey slice13Parent08 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice13Parent08 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice13Parent08_pin08_coverage

theorem slice13Parent08_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice13Parent08 9).all (fun inserted =>
      (parentRouteKeys slice13Parent08 Slice13Routes).contains
        (candidateKey slice13Parent08 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice13Parent08 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice13Parent08_pin09_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
