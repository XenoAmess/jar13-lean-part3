module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice25
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice25Parent07 : Rows := [2040, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 0]

theorem slice25Parent07_original_address : Slice25Parents[7]? = some slice25Parent07 := rfl

#print axioms slice25Parent07_original_address

theorem slice25Parent07_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice25Parent07 0).all (fun inserted =>
      (parentRouteKeys slice25Parent07 Slice25Routes).contains
        (candidateKey slice25Parent07 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice25Parent07 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice25Parent07_pin00_coverage

theorem slice25Parent07_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice25Parent07 1).all (fun inserted =>
      (parentRouteKeys slice25Parent07 Slice25Routes).contains
        (candidateKey slice25Parent07 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice25Parent07 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice25Parent07_pin01_coverage

theorem slice25Parent07_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice25Parent07 2).all (fun inserted =>
      (parentRouteKeys slice25Parent07 Slice25Routes).contains
        (candidateKey slice25Parent07 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice25Parent07 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice25Parent07_pin02_coverage

theorem slice25Parent07_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice25Parent07 3).all (fun inserted =>
      (parentRouteKeys slice25Parent07 Slice25Routes).contains
        (candidateKey slice25Parent07 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice25Parent07 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice25Parent07_pin03_coverage

theorem slice25Parent07_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice25Parent07 4).all (fun inserted =>
      (parentRouteKeys slice25Parent07 Slice25Routes).contains
        (candidateKey slice25Parent07 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice25Parent07 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice25Parent07_pin04_coverage

theorem slice25Parent07_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice25Parent07 5).all (fun inserted =>
      (parentRouteKeys slice25Parent07 Slice25Routes).contains
        (candidateKey slice25Parent07 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice25Parent07 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice25Parent07_pin05_coverage

theorem slice25Parent07_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice25Parent07 6).all (fun inserted =>
      (parentRouteKeys slice25Parent07 Slice25Routes).contains
        (candidateKey slice25Parent07 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice25Parent07 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice25Parent07_pin06_coverage

theorem slice25Parent07_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice25Parent07 7).all (fun inserted =>
      (parentRouteKeys slice25Parent07 Slice25Routes).contains
        (candidateKey slice25Parent07 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice25Parent07 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice25Parent07_pin07_coverage

theorem slice25Parent07_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice25Parent07 8).all (fun inserted =>
      (parentRouteKeys slice25Parent07 Slice25Routes).contains
        (candidateKey slice25Parent07 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice25Parent07 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice25Parent07_pin08_coverage

theorem slice25Parent07_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice25Parent07 9).all (fun inserted =>
      (parentRouteKeys slice25Parent07 Slice25Routes).contains
        (candidateKey slice25Parent07 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice25Parent07 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice25Parent07_pin09_coverage

theorem slice25Parent07_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice25Parent07 10).all (fun inserted =>
      (parentRouteKeys slice25Parent07 Slice25Routes).contains
        (candidateKey slice25Parent07 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice25Parent07 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice25Parent07_pin10_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
