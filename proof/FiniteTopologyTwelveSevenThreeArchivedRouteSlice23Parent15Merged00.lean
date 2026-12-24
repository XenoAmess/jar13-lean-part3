module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice23
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice23Parent15 : Rows := [1800, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 0]

theorem slice23Parent15_original_address : Slice23Parents[15]? = some slice23Parent15 := rfl

#print axioms slice23Parent15_original_address

theorem slice23Parent15_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice23Parent15 0).all (fun inserted =>
      (parentRouteKeys slice23Parent15 Slice23Routes).contains
        (candidateKey slice23Parent15 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice23Parent15 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice23Parent15_pin00_coverage

theorem slice23Parent15_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice23Parent15 1).all (fun inserted =>
      (parentRouteKeys slice23Parent15 Slice23Routes).contains
        (candidateKey slice23Parent15 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice23Parent15 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice23Parent15_pin01_coverage

theorem slice23Parent15_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice23Parent15 2).all (fun inserted =>
      (parentRouteKeys slice23Parent15 Slice23Routes).contains
        (candidateKey slice23Parent15 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice23Parent15 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice23Parent15_pin02_coverage

theorem slice23Parent15_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice23Parent15 3).all (fun inserted =>
      (parentRouteKeys slice23Parent15 Slice23Routes).contains
        (candidateKey slice23Parent15 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice23Parent15 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice23Parent15_pin03_coverage

theorem slice23Parent15_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice23Parent15 4).all (fun inserted =>
      (parentRouteKeys slice23Parent15 Slice23Routes).contains
        (candidateKey slice23Parent15 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice23Parent15 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice23Parent15_pin04_coverage

theorem slice23Parent15_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice23Parent15 5).all (fun inserted =>
      (parentRouteKeys slice23Parent15 Slice23Routes).contains
        (candidateKey slice23Parent15 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice23Parent15 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice23Parent15_pin05_coverage

theorem slice23Parent15_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice23Parent15 6).all (fun inserted =>
      (parentRouteKeys slice23Parent15 Slice23Routes).contains
        (candidateKey slice23Parent15 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice23Parent15 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice23Parent15_pin06_coverage

theorem slice23Parent15_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice23Parent15 7).all (fun inserted =>
      (parentRouteKeys slice23Parent15 Slice23Routes).contains
        (candidateKey slice23Parent15 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice23Parent15 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice23Parent15_pin07_coverage

theorem slice23Parent15_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice23Parent15 8).all (fun inserted =>
      (parentRouteKeys slice23Parent15 Slice23Routes).contains
        (candidateKey slice23Parent15 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice23Parent15 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice23Parent15_pin08_coverage

theorem slice23Parent15_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice23Parent15 9).all (fun inserted =>
      (parentRouteKeys slice23Parent15 Slice23Routes).contains
        (candidateKey slice23Parent15 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice23Parent15 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice23Parent15_pin09_coverage

theorem slice23Parent15_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice23Parent15 10).all (fun inserted =>
      (parentRouteKeys slice23Parent15 Slice23Routes).contains
        (candidateKey slice23Parent15 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice23Parent15 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice23Parent15_pin10_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
