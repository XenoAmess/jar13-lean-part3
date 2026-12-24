module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice12Parent07
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice12Parent07_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice12Parent07 4).all (fun inserted =>
      (parentRouteKeys slice12Parent07 Slice12Routes).contains
        (candidateKey slice12Parent07 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice12Parent07 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice12Parent07_pin04_coverage

theorem slice12Parent07_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice12Parent07 5).all (fun inserted =>
      (parentRouteKeys slice12Parent07 Slice12Routes).contains
        (candidateKey slice12Parent07 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice12Parent07 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice12Parent07_pin05_coverage

theorem slice12Parent07_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice12Parent07 6).all (fun inserted =>
      (parentRouteKeys slice12Parent07 Slice12Routes).contains
        (candidateKey slice12Parent07 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice12Parent07 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice12Parent07_pin06_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
