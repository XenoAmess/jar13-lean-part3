module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice12Parent02
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice12Parent02_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice12Parent02 3).all (fun inserted =>
      (parentRouteKeys slice12Parent02 Slice12Routes).contains
        (candidateKey slice12Parent02 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice12Parent02 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice12Parent02_pin03_coverage

theorem slice12Parent02_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice12Parent02 4).all (fun inserted =>
      (parentRouteKeys slice12Parent02 Slice12Routes).contains
        (candidateKey slice12Parent02 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice12Parent02 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice12Parent02_pin04_coverage

theorem slice12Parent02_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice12Parent02 5).all (fun inserted =>
      (parentRouteKeys slice12Parent02 Slice12Routes).contains
        (candidateKey slice12Parent02 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice12Parent02 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice12Parent02_pin05_coverage

theorem slice12Parent02_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice12Parent02 6).all (fun inserted =>
      (parentRouteKeys slice12Parent02 Slice12Routes).contains
        (candidateKey slice12Parent02 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice12Parent02 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice12Parent02_pin06_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
