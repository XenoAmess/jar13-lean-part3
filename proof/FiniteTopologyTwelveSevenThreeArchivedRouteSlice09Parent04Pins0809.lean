module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice09Parent04
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice09Parent04_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice09Parent04 8).all (fun inserted =>
      (parentRouteKeys slice09Parent04 Slice09Routes).contains
        (candidateKey slice09Parent04 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice09Parent04 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice09Parent04_pin08_coverage

theorem slice09Parent04_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice09Parent04 9).all (fun inserted =>
      (parentRouteKeys slice09Parent04 Slice09Routes).contains
        (candidateKey slice09Parent04 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice09Parent04 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice09Parent04_pin09_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
