module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice23
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice23Parent18 : Rows := [1920, 2040, 2033, 0, 0, 0, 0, 0, 0, 0, 0]

theorem slice23Parent18_original_address : Slice23Parents[18]? = some slice23Parent18 := rfl

#print axioms slice23Parent18_original_address

theorem slice23Parent18_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice23Parent18 0).all (fun inserted =>
      (parentRouteKeys slice23Parent18 Slice23Routes).contains
        (candidateKey slice23Parent18 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice23Parent18 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice23Parent18_pin00_coverage

theorem slice23Parent18_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice23Parent18 1).all (fun inserted =>
      (parentRouteKeys slice23Parent18 Slice23Routes).contains
        (candidateKey slice23Parent18 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice23Parent18 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice23Parent18_pin01_coverage

theorem slice23Parent18_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice23Parent18 2).all (fun inserted =>
      (parentRouteKeys slice23Parent18 Slice23Routes).contains
        (candidateKey slice23Parent18 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice23Parent18 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice23Parent18_pin02_coverage

theorem slice23Parent18_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice23Parent18 3).all (fun inserted =>
      (parentRouteKeys slice23Parent18 Slice23Routes).contains
        (candidateKey slice23Parent18 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice23Parent18 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice23Parent18_pin03_coverage

theorem slice23Parent18_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice23Parent18 4).all (fun inserted =>
      (parentRouteKeys slice23Parent18 Slice23Routes).contains
        (candidateKey slice23Parent18 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice23Parent18 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice23Parent18_pin04_coverage

theorem slice23Parent18_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice23Parent18 5).all (fun inserted =>
      (parentRouteKeys slice23Parent18 Slice23Routes).contains
        (candidateKey slice23Parent18 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice23Parent18 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice23Parent18_pin05_coverage

theorem slice23Parent18_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice23Parent18 6).all (fun inserted =>
      (parentRouteKeys slice23Parent18 Slice23Routes).contains
        (candidateKey slice23Parent18 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice23Parent18 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice23Parent18_pin06_coverage

theorem slice23Parent18_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice23Parent18 7).all (fun inserted =>
      (parentRouteKeys slice23Parent18 Slice23Routes).contains
        (candidateKey slice23Parent18 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice23Parent18 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice23Parent18_pin07_coverage

theorem slice23Parent18_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice23Parent18 8).all (fun inserted =>
      (parentRouteKeys slice23Parent18 Slice23Routes).contains
        (candidateKey slice23Parent18 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice23Parent18 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice23Parent18_pin08_coverage

theorem slice23Parent18_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice23Parent18 9).all (fun inserted =>
      (parentRouteKeys slice23Parent18 Slice23Routes).contains
        (candidateKey slice23Parent18 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice23Parent18 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice23Parent18_pin09_coverage

theorem slice23Parent18_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice23Parent18 10).all (fun inserted =>
      (parentRouteKeys slice23Parent18 Slice23Routes).contains
        (candidateKey slice23Parent18 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice23Parent18 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice23Parent18_pin10_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
