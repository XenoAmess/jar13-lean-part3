module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice19
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice19Parent18 : Rows := [2032, 2032, 1136, 1920, 0, 0, 0, 0, 0, 0, 0]

theorem slice19Parent18_original_address : Slice19Parents[18]? = some slice19Parent18 := rfl

#print axioms slice19Parent18_original_address

theorem slice19Parent18_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent18 0).all (fun inserted =>
      (parentRouteKeys slice19Parent18 Slice19Routes).contains
        (candidateKey slice19Parent18 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent18 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent18_pin00_coverage

theorem slice19Parent18_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent18 1).all (fun inserted =>
      (parentRouteKeys slice19Parent18 Slice19Routes).contains
        (candidateKey slice19Parent18 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent18 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent18_pin01_coverage

theorem slice19Parent18_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent18 2).all (fun inserted =>
      (parentRouteKeys slice19Parent18 Slice19Routes).contains
        (candidateKey slice19Parent18 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent18 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent18_pin02_coverage

theorem slice19Parent18_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent18 3).all (fun inserted =>
      (parentRouteKeys slice19Parent18 Slice19Routes).contains
        (candidateKey slice19Parent18 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent18 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent18_pin03_coverage

theorem slice19Parent18_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent18 4).all (fun inserted =>
      (parentRouteKeys slice19Parent18 Slice19Routes).contains
        (candidateKey slice19Parent18 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent18 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent18_pin04_coverage

theorem slice19Parent18_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent18 5).all (fun inserted =>
      (parentRouteKeys slice19Parent18 Slice19Routes).contains
        (candidateKey slice19Parent18 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent18 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent18_pin05_coverage

theorem slice19Parent18_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent18 6).all (fun inserted =>
      (parentRouteKeys slice19Parent18 Slice19Routes).contains
        (candidateKey slice19Parent18 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent18 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent18_pin06_coverage

theorem slice19Parent18_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent18 7).all (fun inserted =>
      (parentRouteKeys slice19Parent18 Slice19Routes).contains
        (candidateKey slice19Parent18 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent18 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent18_pin07_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
