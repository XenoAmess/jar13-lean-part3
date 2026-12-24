module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice25
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice25Parent09 : Rows := [2040, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 0]

theorem slice25Parent09_original_address : Slice25Parents[9]? = some slice25Parent09 := rfl

#print axioms slice25Parent09_original_address

theorem slice25Parent09_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice25Parent09 0).all (fun inserted =>
      (parentRouteKeys slice25Parent09 Slice25Routes).contains
        (candidateKey slice25Parent09 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice25Parent09 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice25Parent09_pin00_coverage

theorem slice25Parent09_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice25Parent09 1).all (fun inserted =>
      (parentRouteKeys slice25Parent09 Slice25Routes).contains
        (candidateKey slice25Parent09 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice25Parent09 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice25Parent09_pin01_coverage

theorem slice25Parent09_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice25Parent09 2).all (fun inserted =>
      (parentRouteKeys slice25Parent09 Slice25Routes).contains
        (candidateKey slice25Parent09 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice25Parent09 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice25Parent09_pin02_coverage

theorem slice25Parent09_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice25Parent09 3).all (fun inserted =>
      (parentRouteKeys slice25Parent09 Slice25Routes).contains
        (candidateKey slice25Parent09 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice25Parent09 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice25Parent09_pin03_coverage

theorem slice25Parent09_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice25Parent09 4).all (fun inserted =>
      (parentRouteKeys slice25Parent09 Slice25Routes).contains
        (candidateKey slice25Parent09 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice25Parent09 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice25Parent09_pin04_coverage

theorem slice25Parent09_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice25Parent09 5).all (fun inserted =>
      (parentRouteKeys slice25Parent09 Slice25Routes).contains
        (candidateKey slice25Parent09 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice25Parent09 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice25Parent09_pin05_coverage

theorem slice25Parent09_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice25Parent09 6).all (fun inserted =>
      (parentRouteKeys slice25Parent09 Slice25Routes).contains
        (candidateKey slice25Parent09 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice25Parent09 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice25Parent09_pin06_coverage

theorem slice25Parent09_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice25Parent09 7).all (fun inserted =>
      (parentRouteKeys slice25Parent09 Slice25Routes).contains
        (candidateKey slice25Parent09 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice25Parent09 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice25Parent09_pin07_coverage

theorem slice25Parent09_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice25Parent09 8).all (fun inserted =>
      (parentRouteKeys slice25Parent09 Slice25Routes).contains
        (candidateKey slice25Parent09 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice25Parent09 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice25Parent09_pin08_coverage

theorem slice25Parent09_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice25Parent09 9).all (fun inserted =>
      (parentRouteKeys slice25Parent09 Slice25Routes).contains
        (candidateKey slice25Parent09 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice25Parent09 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice25Parent09_pin09_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
