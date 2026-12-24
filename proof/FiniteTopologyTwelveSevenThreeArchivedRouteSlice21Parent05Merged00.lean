module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice21
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice21Parent05 : Rows := [2032, 2032, 1920, 1536, 0, 0, 0, 0, 0, 0, 0]

theorem slice21Parent05_original_address : Slice21Parents[5]? = some slice21Parent05 := rfl

#print axioms slice21Parent05_original_address

theorem slice21Parent05_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent05 0).all (fun inserted =>
      (parentRouteKeys slice21Parent05 Slice21Routes).contains
        (candidateKey slice21Parent05 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent05 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent05_pin00_coverage

theorem slice21Parent05_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent05 1).all (fun inserted =>
      (parentRouteKeys slice21Parent05 Slice21Routes).contains
        (candidateKey slice21Parent05 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent05 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent05_pin01_coverage

theorem slice21Parent05_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent05 2).all (fun inserted =>
      (parentRouteKeys slice21Parent05 Slice21Routes).contains
        (candidateKey slice21Parent05 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent05 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent05_pin02_coverage

theorem slice21Parent05_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent05 3).all (fun inserted =>
      (parentRouteKeys slice21Parent05 Slice21Routes).contains
        (candidateKey slice21Parent05 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent05 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent05_pin03_coverage

theorem slice21Parent05_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent05 4).all (fun inserted =>
      (parentRouteKeys slice21Parent05 Slice21Routes).contains
        (candidateKey slice21Parent05 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent05 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent05_pin04_coverage

theorem slice21Parent05_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent05 5).all (fun inserted =>
      (parentRouteKeys slice21Parent05 Slice21Routes).contains
        (candidateKey slice21Parent05 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent05 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent05_pin05_coverage

theorem slice21Parent05_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent05 6).all (fun inserted =>
      (parentRouteKeys slice21Parent05 Slice21Routes).contains
        (candidateKey slice21Parent05 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent05 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent05_pin06_coverage

theorem slice21Parent05_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent05 7).all (fun inserted =>
      (parentRouteKeys slice21Parent05 Slice21Routes).contains
        (candidateKey slice21Parent05 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent05 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent05_pin07_coverage

theorem slice21Parent05_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent05 8).all (fun inserted =>
      (parentRouteKeys slice21Parent05 Slice21Routes).contains
        (candidateKey slice21Parent05 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent05 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent05_pin08_coverage

theorem slice21Parent05_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent05 9).all (fun inserted =>
      (parentRouteKeys slice21Parent05 Slice21Routes).contains
        (candidateKey slice21Parent05 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent05 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent05_pin09_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
