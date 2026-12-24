module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice21
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice21Parent11 : Rows := [2032, 2032, 1984, 1024, 0, 0, 0, 0, 0, 0, 0]

theorem slice21Parent11_original_address : Slice21Parents[11]? = some slice21Parent11 := rfl

#print axioms slice21Parent11_original_address

theorem slice21Parent11_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent11 0).all (fun inserted =>
      (parentRouteKeys slice21Parent11 Slice21Routes).contains
        (candidateKey slice21Parent11 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent11 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent11_pin00_coverage

theorem slice21Parent11_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent11 1).all (fun inserted =>
      (parentRouteKeys slice21Parent11 Slice21Routes).contains
        (candidateKey slice21Parent11 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent11 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent11_pin01_coverage

theorem slice21Parent11_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent11 2).all (fun inserted =>
      (parentRouteKeys slice21Parent11 Slice21Routes).contains
        (candidateKey slice21Parent11 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent11 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent11_pin02_coverage

theorem slice21Parent11_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent11 3).all (fun inserted =>
      (parentRouteKeys slice21Parent11 Slice21Routes).contains
        (candidateKey slice21Parent11 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent11 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent11_pin03_coverage

theorem slice21Parent11_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent11 4).all (fun inserted =>
      (parentRouteKeys slice21Parent11 Slice21Routes).contains
        (candidateKey slice21Parent11 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent11 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent11_pin04_coverage

theorem slice21Parent11_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent11 5).all (fun inserted =>
      (parentRouteKeys slice21Parent11 Slice21Routes).contains
        (candidateKey slice21Parent11 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent11 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent11_pin05_coverage

theorem slice21Parent11_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent11 6).all (fun inserted =>
      (parentRouteKeys slice21Parent11 Slice21Routes).contains
        (candidateKey slice21Parent11 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent11 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent11_pin06_coverage

theorem slice21Parent11_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent11 7).all (fun inserted =>
      (parentRouteKeys slice21Parent11 Slice21Routes).contains
        (candidateKey slice21Parent11 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent11 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent11_pin07_coverage

theorem slice21Parent11_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent11 8).all (fun inserted =>
      (parentRouteKeys slice21Parent11 Slice21Routes).contains
        (candidateKey slice21Parent11 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent11 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent11_pin08_coverage

theorem slice21Parent11_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent11 9).all (fun inserted =>
      (parentRouteKeys slice21Parent11 Slice21Routes).contains
        (candidateKey slice21Parent11 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent11 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent11_pin09_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
