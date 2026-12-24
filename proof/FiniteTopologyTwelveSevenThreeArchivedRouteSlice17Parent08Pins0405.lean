module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice17Parent08
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice17Parent08_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice17Parent08 4).all (fun inserted =>
      (parentRouteKeys slice17Parent08 Slice17Routes).contains
        (candidateKey slice17Parent08 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice17Parent08 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice17Parent08_pin04_coverage

theorem slice17Parent08_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice17Parent08 5).all (fun inserted =>
      (parentRouteKeys slice17Parent08 Slice17Routes).contains
        (candidateKey slice17Parent08 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice17Parent08 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice17Parent08_pin05_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
