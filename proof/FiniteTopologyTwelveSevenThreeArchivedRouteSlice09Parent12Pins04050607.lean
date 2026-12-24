module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice09Parent12
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice09Parent12_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice09Parent12 4).all (fun inserted =>
      (parentRouteKeys slice09Parent12 Slice09Routes).contains
        (candidateKey slice09Parent12 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice09Parent12 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice09Parent12_pin04_coverage

theorem slice09Parent12_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice09Parent12 5).all (fun inserted =>
      (parentRouteKeys slice09Parent12 Slice09Routes).contains
        (candidateKey slice09Parent12 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice09Parent12 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice09Parent12_pin05_coverage

theorem slice09Parent12_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice09Parent12 6).all (fun inserted =>
      (parentRouteKeys slice09Parent12 Slice09Routes).contains
        (candidateKey slice09Parent12 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice09Parent12 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice09Parent12_pin06_coverage

theorem slice09Parent12_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice09Parent12 7).all (fun inserted =>
      (parentRouteKeys slice09Parent12 Slice09Routes).contains
        (candidateKey slice09Parent12 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice09Parent12 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice09Parent12_pin07_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
