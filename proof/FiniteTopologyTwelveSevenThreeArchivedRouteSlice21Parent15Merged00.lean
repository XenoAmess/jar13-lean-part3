module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice21
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice21Parent15 : Rows := [2032, 2032, 1984, 1984, 0, 0, 0, 0, 0, 0, 0]

theorem slice21Parent15_original_address : Slice21Parents[15]? = some slice21Parent15 := rfl

#print axioms slice21Parent15_original_address

theorem slice21Parent15_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent15 0).all (fun inserted =>
      (parentRouteKeys slice21Parent15 Slice21Routes).contains
        (candidateKey slice21Parent15 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent15 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent15_pin00_coverage

theorem slice21Parent15_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent15 1).all (fun inserted =>
      (parentRouteKeys slice21Parent15 Slice21Routes).contains
        (candidateKey slice21Parent15 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent15 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent15_pin01_coverage

theorem slice21Parent15_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent15 2).all (fun inserted =>
      (parentRouteKeys slice21Parent15 Slice21Routes).contains
        (candidateKey slice21Parent15 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent15 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent15_pin02_coverage

theorem slice21Parent15_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent15 3).all (fun inserted =>
      (parentRouteKeys slice21Parent15 Slice21Routes).contains
        (candidateKey slice21Parent15 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent15 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent15_pin03_coverage

theorem slice21Parent15_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent15 4).all (fun inserted =>
      (parentRouteKeys slice21Parent15 Slice21Routes).contains
        (candidateKey slice21Parent15 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent15 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent15_pin04_coverage

theorem slice21Parent15_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent15 5).all (fun inserted =>
      (parentRouteKeys slice21Parent15 Slice21Routes).contains
        (candidateKey slice21Parent15 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent15 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent15_pin05_coverage

theorem slice21Parent15_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent15 6).all (fun inserted =>
      (parentRouteKeys slice21Parent15 Slice21Routes).contains
        (candidateKey slice21Parent15 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent15 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent15_pin06_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
