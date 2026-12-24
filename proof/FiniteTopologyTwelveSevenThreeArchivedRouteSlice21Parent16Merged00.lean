module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice21
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice21Parent16 : Rows := [2032, 2032, 1984, 2033, 0, 0, 0, 0, 0, 0, 0]

theorem slice21Parent16_original_address : Slice21Parents[16]? = some slice21Parent16 := rfl

#print axioms slice21Parent16_original_address

theorem slice21Parent16_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent16 0).all (fun inserted =>
      (parentRouteKeys slice21Parent16 Slice21Routes).contains
        (candidateKey slice21Parent16 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent16 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent16_pin00_coverage

theorem slice21Parent16_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent16 1).all (fun inserted =>
      (parentRouteKeys slice21Parent16 Slice21Routes).contains
        (candidateKey slice21Parent16 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent16 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent16_pin01_coverage

theorem slice21Parent16_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent16 2).all (fun inserted =>
      (parentRouteKeys slice21Parent16 Slice21Routes).contains
        (candidateKey slice21Parent16 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent16 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent16_pin02_coverage

theorem slice21Parent16_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent16 3).all (fun inserted =>
      (parentRouteKeys slice21Parent16 Slice21Routes).contains
        (candidateKey slice21Parent16 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent16 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent16_pin03_coverage

theorem slice21Parent16_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent16 4).all (fun inserted =>
      (parentRouteKeys slice21Parent16 Slice21Routes).contains
        (candidateKey slice21Parent16 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent16 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent16_pin04_coverage

theorem slice21Parent16_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent16 5).all (fun inserted =>
      (parentRouteKeys slice21Parent16 Slice21Routes).contains
        (candidateKey slice21Parent16 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent16 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent16_pin05_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
