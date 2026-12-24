module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice12Parent01
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice12Parent01_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice12Parent01 7).all (fun inserted =>
      (parentRouteKeys slice12Parent01 Slice12Routes).contains
        (candidateKey slice12Parent01 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice12Parent01 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice12Parent01_pin07_coverage

theorem slice12Parent01_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice12Parent01 8).all (fun inserted =>
      (parentRouteKeys slice12Parent01 Slice12Routes).contains
        (candidateKey slice12Parent01 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice12Parent01 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice12Parent01_pin08_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
