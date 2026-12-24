module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice21
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice21Parent02 : Rows := [2032, 2032, 1888, 1920, 0, 0, 0, 0, 0, 0, 0]

theorem slice21Parent02_original_address : Slice21Parents[2]? = some slice21Parent02 := rfl

#print axioms slice21Parent02_original_address

theorem slice21Parent02_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent02 0).all (fun inserted =>
      (parentRouteKeys slice21Parent02 Slice21Routes).contains
        (candidateKey slice21Parent02 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent02 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent02_pin00_coverage

theorem slice21Parent02_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent02 1).all (fun inserted =>
      (parentRouteKeys slice21Parent02 Slice21Routes).contains
        (candidateKey slice21Parent02 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent02 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent02_pin01_coverage

theorem slice21Parent02_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent02 2).all (fun inserted =>
      (parentRouteKeys slice21Parent02 Slice21Routes).contains
        (candidateKey slice21Parent02 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent02 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent02_pin02_coverage

theorem slice21Parent02_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent02 3).all (fun inserted =>
      (parentRouteKeys slice21Parent02 Slice21Routes).contains
        (candidateKey slice21Parent02 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent02 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent02_pin03_coverage

theorem slice21Parent02_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent02 4).all (fun inserted =>
      (parentRouteKeys slice21Parent02 Slice21Routes).contains
        (candidateKey slice21Parent02 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent02 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent02_pin04_coverage

theorem slice21Parent02_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent02 5).all (fun inserted =>
      (parentRouteKeys slice21Parent02 Slice21Routes).contains
        (candidateKey slice21Parent02 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent02 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent02_pin05_coverage

theorem slice21Parent02_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent02 6).all (fun inserted =>
      (parentRouteKeys slice21Parent02 Slice21Routes).contains
        (candidateKey slice21Parent02 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent02 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent02_pin06_coverage

theorem slice21Parent02_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent02 7).all (fun inserted =>
      (parentRouteKeys slice21Parent02 Slice21Routes).contains
        (candidateKey slice21Parent02 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent02 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent02_pin07_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
