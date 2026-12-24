module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice14Parent00
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice14Parent00_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice14Parent00 4).all (fun inserted =>
      (parentRouteKeys slice14Parent00 Slice14Routes).contains
        (candidateKey slice14Parent00 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice14Parent00 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice14Parent00_pin04_coverage

theorem slice14Parent00_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice14Parent00 5).all (fun inserted =>
      (parentRouteKeys slice14Parent00 Slice14Routes).contains
        (candidateKey slice14Parent00 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice14Parent00 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice14Parent00_pin05_coverage

theorem slice14Parent00_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice14Parent00 6).all (fun inserted =>
      (parentRouteKeys slice14Parent00 Slice14Routes).contains
        (candidateKey slice14Parent00 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice14Parent00 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice14Parent00_pin06_coverage

theorem slice14Parent00_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice14Parent00 7).all (fun inserted =>
      (parentRouteKeys slice14Parent00 Slice14Routes).contains
        (candidateKey slice14Parent00 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice14Parent00 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice14Parent00_pin07_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
