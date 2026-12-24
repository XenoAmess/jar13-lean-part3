module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice21
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice21Parent18 : Rows := [2032, 2032, 2016, 1024, 0, 0, 0, 0, 0, 0, 0]

theorem slice21Parent18_original_address : Slice21Parents[18]? = some slice21Parent18 := rfl

#print axioms slice21Parent18_original_address

theorem slice21Parent18_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent18 0).all (fun inserted =>
      (parentRouteKeys slice21Parent18 Slice21Routes).contains
        (candidateKey slice21Parent18 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent18 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent18_pin00_coverage

theorem slice21Parent18_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent18 1).all (fun inserted =>
      (parentRouteKeys slice21Parent18 Slice21Routes).contains
        (candidateKey slice21Parent18 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent18 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent18_pin01_coverage

theorem slice21Parent18_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent18 2).all (fun inserted =>
      (parentRouteKeys slice21Parent18 Slice21Routes).contains
        (candidateKey slice21Parent18 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent18 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent18_pin02_coverage

theorem slice21Parent18_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent18 3).all (fun inserted =>
      (parentRouteKeys slice21Parent18 Slice21Routes).contains
        (candidateKey slice21Parent18 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent18 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent18_pin03_coverage

theorem slice21Parent18_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent18 4).all (fun inserted =>
      (parentRouteKeys slice21Parent18 Slice21Routes).contains
        (candidateKey slice21Parent18 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent18 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent18_pin04_coverage

theorem slice21Parent18_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent18 5).all (fun inserted =>
      (parentRouteKeys slice21Parent18 Slice21Routes).contains
        (candidateKey slice21Parent18 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent18 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent18_pin05_coverage

theorem slice21Parent18_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent18 6).all (fun inserted =>
      (parentRouteKeys slice21Parent18 Slice21Routes).contains
        (candidateKey slice21Parent18 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent18 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent18_pin06_coverage

theorem slice21Parent18_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent18 7).all (fun inserted =>
      (parentRouteKeys slice21Parent18 Slice21Routes).contains
        (candidateKey slice21Parent18 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent18 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent18_pin07_coverage

theorem slice21Parent18_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent18 8).all (fun inserted =>
      (parentRouteKeys slice21Parent18 Slice21Routes).contains
        (candidateKey slice21Parent18 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent18 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent18_pin08_coverage

theorem slice21Parent18_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent18 9).all (fun inserted =>
      (parentRouteKeys slice21Parent18 Slice21Routes).contains
        (candidateKey slice21Parent18 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent18 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent18_pin09_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
