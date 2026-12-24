module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice25
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice25Parent02 : Rows := [2040, 2024, 2032, 0, 0, 0, 0, 0, 0, 0, 0]

theorem slice25Parent02_original_address : Slice25Parents[2]? = some slice25Parent02 := rfl

#print axioms slice25Parent02_original_address

theorem slice25Parent02_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice25Parent02 0).all (fun inserted =>
      (parentRouteKeys slice25Parent02 Slice25Routes).contains
        (candidateKey slice25Parent02 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice25Parent02 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice25Parent02_pin00_coverage

theorem slice25Parent02_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice25Parent02 1).all (fun inserted =>
      (parentRouteKeys slice25Parent02 Slice25Routes).contains
        (candidateKey slice25Parent02 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice25Parent02 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice25Parent02_pin01_coverage

theorem slice25Parent02_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice25Parent02 2).all (fun inserted =>
      (parentRouteKeys slice25Parent02 Slice25Routes).contains
        (candidateKey slice25Parent02 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice25Parent02 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice25Parent02_pin02_coverage

theorem slice25Parent02_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice25Parent02 3).all (fun inserted =>
      (parentRouteKeys slice25Parent02 Slice25Routes).contains
        (candidateKey slice25Parent02 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice25Parent02 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice25Parent02_pin03_coverage

theorem slice25Parent02_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice25Parent02 4).all (fun inserted =>
      (parentRouteKeys slice25Parent02 Slice25Routes).contains
        (candidateKey slice25Parent02 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice25Parent02 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice25Parent02_pin04_coverage

theorem slice25Parent02_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice25Parent02 5).all (fun inserted =>
      (parentRouteKeys slice25Parent02 Slice25Routes).contains
        (candidateKey slice25Parent02 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice25Parent02 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice25Parent02_pin05_coverage

theorem slice25Parent02_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice25Parent02 6).all (fun inserted =>
      (parentRouteKeys slice25Parent02 Slice25Routes).contains
        (candidateKey slice25Parent02 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice25Parent02 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice25Parent02_pin06_coverage

theorem slice25Parent02_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice25Parent02 7).all (fun inserted =>
      (parentRouteKeys slice25Parent02 Slice25Routes).contains
        (candidateKey slice25Parent02 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice25Parent02 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice25Parent02_pin07_coverage

theorem slice25Parent02_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice25Parent02 8).all (fun inserted =>
      (parentRouteKeys slice25Parent02 Slice25Routes).contains
        (candidateKey slice25Parent02 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice25Parent02 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice25Parent02_pin08_coverage

theorem slice25Parent02_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice25Parent02 9).all (fun inserted =>
      (parentRouteKeys slice25Parent02 Slice25Routes).contains
        (candidateKey slice25Parent02 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice25Parent02 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice25Parent02_pin09_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
