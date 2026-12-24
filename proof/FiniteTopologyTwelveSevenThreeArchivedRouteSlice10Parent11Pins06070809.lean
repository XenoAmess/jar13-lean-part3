module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice10Parent11
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice10Parent11_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice10Parent11 6).all (fun inserted =>
      (parentRouteKeys slice10Parent11 Slice10Routes).contains
        (candidateKey slice10Parent11 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice10Parent11 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice10Parent11_pin06_coverage

theorem slice10Parent11_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice10Parent11 7).all (fun inserted =>
      (parentRouteKeys slice10Parent11 Slice10Routes).contains
        (candidateKey slice10Parent11 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice10Parent11 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice10Parent11_pin07_coverage

theorem slice10Parent11_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice10Parent11 8).all (fun inserted =>
      (parentRouteKeys slice10Parent11 Slice10Routes).contains
        (candidateKey slice10Parent11 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice10Parent11 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice10Parent11_pin08_coverage

theorem slice10Parent11_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice10Parent11 9).all (fun inserted =>
      (parentRouteKeys slice10Parent11 Slice10Routes).contains
        (candidateKey slice10Parent11 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice10Parent11 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice10Parent11_pin09_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
