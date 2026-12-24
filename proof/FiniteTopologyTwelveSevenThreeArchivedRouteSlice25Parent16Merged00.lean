module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice25
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice25Parent16 : Rows := [2040, 2040, 2016, 0, 0, 0, 0, 0, 0, 0, 0]

theorem slice25Parent16_original_address : Slice25Parents[16]? = some slice25Parent16 := rfl

#print axioms slice25Parent16_original_address

theorem slice25Parent16_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice25Parent16 0).all (fun inserted =>
      (parentRouteKeys slice25Parent16 Slice25Routes).contains
        (candidateKey slice25Parent16 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice25Parent16 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice25Parent16_pin00_coverage

theorem slice25Parent16_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice25Parent16 1).all (fun inserted =>
      (parentRouteKeys slice25Parent16 Slice25Routes).contains
        (candidateKey slice25Parent16 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice25Parent16 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice25Parent16_pin01_coverage

theorem slice25Parent16_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice25Parent16 2).all (fun inserted =>
      (parentRouteKeys slice25Parent16 Slice25Routes).contains
        (candidateKey slice25Parent16 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice25Parent16 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice25Parent16_pin02_coverage

theorem slice25Parent16_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice25Parent16 3).all (fun inserted =>
      (parentRouteKeys slice25Parent16 Slice25Routes).contains
        (candidateKey slice25Parent16 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice25Parent16 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice25Parent16_pin03_coverage

theorem slice25Parent16_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice25Parent16 4).all (fun inserted =>
      (parentRouteKeys slice25Parent16 Slice25Routes).contains
        (candidateKey slice25Parent16 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice25Parent16 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice25Parent16_pin04_coverage

theorem slice25Parent16_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice25Parent16 5).all (fun inserted =>
      (parentRouteKeys slice25Parent16 Slice25Routes).contains
        (candidateKey slice25Parent16 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice25Parent16 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice25Parent16_pin05_coverage

theorem slice25Parent16_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice25Parent16 6).all (fun inserted =>
      (parentRouteKeys slice25Parent16 Slice25Routes).contains
        (candidateKey slice25Parent16 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice25Parent16 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice25Parent16_pin06_coverage

theorem slice25Parent16_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice25Parent16 7).all (fun inserted =>
      (parentRouteKeys slice25Parent16 Slice25Routes).contains
        (candidateKey slice25Parent16 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice25Parent16 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice25Parent16_pin07_coverage

theorem slice25Parent16_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice25Parent16 8).all (fun inserted =>
      (parentRouteKeys slice25Parent16 Slice25Routes).contains
        (candidateKey slice25Parent16 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice25Parent16 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice25Parent16_pin08_coverage

theorem slice25Parent16_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice25Parent16 9).all (fun inserted =>
      (parentRouteKeys slice25Parent16 Slice25Routes).contains
        (candidateKey slice25Parent16 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice25Parent16 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice25Parent16_pin09_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
