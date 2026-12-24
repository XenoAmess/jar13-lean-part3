module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice23
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice23Parent10 : Rows := [1544, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 0]

theorem slice23Parent10_original_address : Slice23Parents[10]? = some slice23Parent10 := rfl

#print axioms slice23Parent10_original_address

theorem slice23Parent10_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice23Parent10 0).all (fun inserted =>
      (parentRouteKeys slice23Parent10 Slice23Routes).contains
        (candidateKey slice23Parent10 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice23Parent10 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice23Parent10_pin00_coverage

theorem slice23Parent10_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice23Parent10 1).all (fun inserted =>
      (parentRouteKeys slice23Parent10 Slice23Routes).contains
        (candidateKey slice23Parent10 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice23Parent10 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice23Parent10_pin01_coverage

theorem slice23Parent10_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice23Parent10 2).all (fun inserted =>
      (parentRouteKeys slice23Parent10 Slice23Routes).contains
        (candidateKey slice23Parent10 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice23Parent10 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice23Parent10_pin02_coverage

theorem slice23Parent10_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice23Parent10 3).all (fun inserted =>
      (parentRouteKeys slice23Parent10 Slice23Routes).contains
        (candidateKey slice23Parent10 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice23Parent10 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice23Parent10_pin03_coverage

theorem slice23Parent10_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice23Parent10 4).all (fun inserted =>
      (parentRouteKeys slice23Parent10 Slice23Routes).contains
        (candidateKey slice23Parent10 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice23Parent10 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice23Parent10_pin04_coverage

theorem slice23Parent10_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice23Parent10 5).all (fun inserted =>
      (parentRouteKeys slice23Parent10 Slice23Routes).contains
        (candidateKey slice23Parent10 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice23Parent10 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice23Parent10_pin05_coverage

theorem slice23Parent10_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice23Parent10 6).all (fun inserted =>
      (parentRouteKeys slice23Parent10 Slice23Routes).contains
        (candidateKey slice23Parent10 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice23Parent10 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice23Parent10_pin06_coverage

theorem slice23Parent10_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice23Parent10 7).all (fun inserted =>
      (parentRouteKeys slice23Parent10 Slice23Routes).contains
        (candidateKey slice23Parent10 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice23Parent10 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice23Parent10_pin07_coverage

theorem slice23Parent10_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice23Parent10 8).all (fun inserted =>
      (parentRouteKeys slice23Parent10 Slice23Routes).contains
        (candidateKey slice23Parent10 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice23Parent10 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice23Parent10_pin08_coverage

theorem slice23Parent10_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice23Parent10 9).all (fun inserted =>
      (parentRouteKeys slice23Parent10 Slice23Routes).contains
        (candidateKey slice23Parent10 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice23Parent10 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice23Parent10_pin09_coverage

theorem slice23Parent10_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice23Parent10 10).all (fun inserted =>
      (parentRouteKeys slice23Parent10 Slice23Routes).contains
        (candidateKey slice23Parent10 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice23Parent10 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice23Parent10_pin10_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
