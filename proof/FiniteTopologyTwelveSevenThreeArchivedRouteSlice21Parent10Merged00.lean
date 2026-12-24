module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice21
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice21Parent10 : Rows := [2032, 2032, 1968, 1984, 0, 0, 0, 0, 0, 0, 0]

theorem slice21Parent10_original_address : Slice21Parents[10]? = some slice21Parent10 := rfl

#print axioms slice21Parent10_original_address

theorem slice21Parent10_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent10 0).all (fun inserted =>
      (parentRouteKeys slice21Parent10 Slice21Routes).contains
        (candidateKey slice21Parent10 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent10 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent10_pin00_coverage

theorem slice21Parent10_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent10 1).all (fun inserted =>
      (parentRouteKeys slice21Parent10 Slice21Routes).contains
        (candidateKey slice21Parent10 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent10 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent10_pin01_coverage

theorem slice21Parent10_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent10 2).all (fun inserted =>
      (parentRouteKeys slice21Parent10 Slice21Routes).contains
        (candidateKey slice21Parent10 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent10 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent10_pin02_coverage

theorem slice21Parent10_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent10 3).all (fun inserted =>
      (parentRouteKeys slice21Parent10 Slice21Routes).contains
        (candidateKey slice21Parent10 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent10 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent10_pin03_coverage

theorem slice21Parent10_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent10 4).all (fun inserted =>
      (parentRouteKeys slice21Parent10 Slice21Routes).contains
        (candidateKey slice21Parent10 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent10 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent10_pin04_coverage

theorem slice21Parent10_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent10 5).all (fun inserted =>
      (parentRouteKeys slice21Parent10 Slice21Routes).contains
        (candidateKey slice21Parent10 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent10 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent10_pin05_coverage

theorem slice21Parent10_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent10 6).all (fun inserted =>
      (parentRouteKeys slice21Parent10 Slice21Routes).contains
        (candidateKey slice21Parent10 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent10 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent10_pin06_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
