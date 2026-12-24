module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice12Parent12
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice12Parent12_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice12Parent12 7).all (fun inserted =>
      (parentRouteKeys slice12Parent12 Slice12Routes).contains
        (candidateKey slice12Parent12 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice12Parent12 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice12Parent12_pin07_coverage

theorem slice12Parent12_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice12Parent12 8).all (fun inserted =>
      (parentRouteKeys slice12Parent12 Slice12Routes).contains
        (candidateKey slice12Parent12 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice12Parent12 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice12Parent12_pin08_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
