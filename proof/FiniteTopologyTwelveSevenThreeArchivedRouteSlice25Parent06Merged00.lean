module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice25
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice25Parent06 : Rows := [2040, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 0]

theorem slice25Parent06_original_address : Slice25Parents[6]? = some slice25Parent06 := rfl

#print axioms slice25Parent06_original_address

theorem slice25Parent06_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice25Parent06 0).all (fun inserted =>
      (parentRouteKeys slice25Parent06 Slice25Routes).contains
        (candidateKey slice25Parent06 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice25Parent06 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice25Parent06_pin00_coverage

theorem slice25Parent06_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice25Parent06 1).all (fun inserted =>
      (parentRouteKeys slice25Parent06 Slice25Routes).contains
        (candidateKey slice25Parent06 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice25Parent06 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice25Parent06_pin01_coverage

theorem slice25Parent06_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice25Parent06 2).all (fun inserted =>
      (parentRouteKeys slice25Parent06 Slice25Routes).contains
        (candidateKey slice25Parent06 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice25Parent06 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice25Parent06_pin02_coverage

theorem slice25Parent06_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice25Parent06 3).all (fun inserted =>
      (parentRouteKeys slice25Parent06 Slice25Routes).contains
        (candidateKey slice25Parent06 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice25Parent06 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice25Parent06_pin03_coverage

theorem slice25Parent06_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice25Parent06 4).all (fun inserted =>
      (parentRouteKeys slice25Parent06 Slice25Routes).contains
        (candidateKey slice25Parent06 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice25Parent06 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice25Parent06_pin04_coverage

theorem slice25Parent06_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice25Parent06 5).all (fun inserted =>
      (parentRouteKeys slice25Parent06 Slice25Routes).contains
        (candidateKey slice25Parent06 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice25Parent06 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice25Parent06_pin05_coverage

theorem slice25Parent06_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice25Parent06 6).all (fun inserted =>
      (parentRouteKeys slice25Parent06 Slice25Routes).contains
        (candidateKey slice25Parent06 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice25Parent06 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice25Parent06_pin06_coverage

theorem slice25Parent06_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice25Parent06 7).all (fun inserted =>
      (parentRouteKeys slice25Parent06 Slice25Routes).contains
        (candidateKey slice25Parent06 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice25Parent06 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice25Parent06_pin07_coverage

theorem slice25Parent06_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice25Parent06 8).all (fun inserted =>
      (parentRouteKeys slice25Parent06 Slice25Routes).contains
        (candidateKey slice25Parent06 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice25Parent06 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice25Parent06_pin08_coverage

theorem slice25Parent06_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice25Parent06 9).all (fun inserted =>
      (parentRouteKeys slice25Parent06 Slice25Routes).contains
        (candidateKey slice25Parent06 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice25Parent06 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice25Parent06_pin09_coverage

theorem slice25Parent06_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice25Parent06 10).all (fun inserted =>
      (parentRouteKeys slice25Parent06 Slice25Routes).contains
        (candidateKey slice25Parent06 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice25Parent06 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice25Parent06_pin10_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
