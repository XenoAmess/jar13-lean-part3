module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice14Parent15
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice14Parent15_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice14Parent15 4).all (fun inserted =>
      (parentRouteKeys slice14Parent15 Slice14Routes).contains
        (candidateKey slice14Parent15 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice14Parent15 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice14Parent15_pin04_coverage

theorem slice14Parent15_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice14Parent15 5).all (fun inserted =>
      (parentRouteKeys slice14Parent15 Slice14Routes).contains
        (candidateKey slice14Parent15 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice14Parent15 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice14Parent15_pin05_coverage

theorem slice14Parent15_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice14Parent15 6).all (fun inserted =>
      (parentRouteKeys slice14Parent15 Slice14Routes).contains
        (candidateKey slice14Parent15 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice14Parent15 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice14Parent15_pin06_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
